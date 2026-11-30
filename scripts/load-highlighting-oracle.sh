#!/usr/bin/env bash
# An interaction load writes its imports' interfaces: to a temp cache, never
# next to the reference corpus's or a library's sources (see scripts/gate.sh).
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Differential oracle for the highlighting a `NonInteractive` `Cmd_load`
# prints: `ragda --interaction` against the reference `agda` 2.9.0.
#
#   scripts/load-highlighting-oracle.sh [path-to-ragda]
#
# What is being held
# ------------------
# `Cmd_load` at highlighting level `NonInteractive` prints, between the
# prologue and the status line, the file's token highlighting, a `Partial`
# chunk per top-level declaration, a `Full` chunk per `highlight_` call during
# checking (name kinds from the signature *at that moment*, plus the tokens
# of the declaration's range that no earlier chunk consumed), and the
# left-over tokens (`Interaction/Imports.hs:1389-1517`).  The port is
# `agda_tc::interaction::highlighting` (the events) and
# `Session::load_highlighting` (the token bookkeeping and the printing).
#
# Rows
# ----
#   Acc*  the whole transcript must equal `agda`'s, word for word.
#   Ref*  ragda must *refuse* the load ("not implemented in this port"), and
#         must not print a different transcript.  A Ref row that comes to
#         match `agda` is reported so it can be promoted.
#
# Any other ragda answer -- a transcript that differs from `agda`'s without a
# refusal -- is a WRONG-OUTPUT, which is what this oracle exists to catch.
#
# Must-fail, measured when this was written (each mutation, then reverted):
#   * `Session::load_highlighting` never consuming `stTokens` for a `Full`
#     event: every Acc row becomes WRONG-OUTPUT (the tokens are printed
#     again in the left-over chunk).
#   * `merge_name_kind` letting `Postulate` win instead of yield: every Acc
#     row but AccSyntaxDecl becomes WRONG-OUTPUT (`function` -> `postulate`).
#   * (was a Ref row; promoted when highlightWarning was ported) dropping the
#     CATCHALL highlightWarning: AccNonExactSplit becomes
#     WRONG-OUTPUT (its `catchallclause` chunk is missing).
#   * `checkNoShadowing` keeping occurrences newest first: AccShadowing
#     becomes WRONG-OUTPUT (the later `A` is marked instead of the earlier).
#   * `interactive_trivial` always true: RefInteractiveDefinition becomes
#     WRONG-OUTPUT (agda's `typechecks` chunks are missing).
set -uo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
RAGDA="${1:-${RAGDA:-$here/target/release/ragda}}"
RAGDA="$(cd "$(dirname "$RAGDA")" && pwd)/$(basename "$RAGDA")"
AGDA="${AGDA_BIN:-agda}"
AGDA_REPO="${AGDA_REFERENCE_REPO:-$HOME/agda}"

command -v "$AGDA" >/dev/null 2>&1 || {
  echo "load-highlighting-oracle: no reference \`agda\` on PATH; skipping" >&2
  exit 0
}

D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT

filt() {
  sed -E -e 's/\\n/ /g' \
         -e 's/Agda2> //g' \
         -e "s#$D/##g" \
         -e 's/ +/ /g' \
  | tr -s '[:space:]' '\n' | grep -v '^$'
}

run_one() {  # $1 = binary, $2 = module file, $3 = highlighting level
  local bin=$1 f=$2 lvl=${3:-NonInteractive}
  printf 'IOTCM "%s" %s Direct (Cmd_load "%s" [])\n' "$f" "$lvl" "$f" > "$D/in"
  rm -rf "$D/_build"
  ( cd "$D" && Agda_datadir="$AGDA_REPO/src/data" timeout 60 "$bin" -v0 -i . \
      --interaction --ignore-interfaces --no-default-libraries --color=never \
      < "$D/in" ) 2>/dev/null | filt
}

bad=0
check() {  # $1 = row name (also the module name), $2 = body, $3 = level
  local name=$1 body=$2 f="$D/$1.agda" lvl=${3:-NonInteractive}
  printf '%s' "$body" > "$f"
  run_one "$AGDA"  "$f" "$lvl" > "$D/agda.out"
  run_one "$RAGDA" "$f" "$lvl" > "$D/ragda.out"
  local same=0 refused=0
  cmp -s "$D/agda.out" "$D/ragda.out" && same=1
  grep -q 'implemented' "$D/ragda.out" && grep -q 'this' "$D/ragda.out" && refused=1
  case "$name:$same:$refused" in
    Acc*:1:*) printf '  ok      %s\n' "$name" ;;
    Ref*:0:1) printf '  refused %s\n' "$name" ;;
    Ref*:1:*) echo "UNEXPECTED-MATCH $name: promote it to Acc"; bad=$((bad+1)) ;;
    Acc*:0:1) echo "OVER-REFUSE $name"; bad=$((bad+1)) ;;
    *)        echo "WRONG-OUTPUT $name"
              diff "$D/agda.out" "$D/ragda.out" | head -20 | sed 's/^/    /'
              bad=$((bad+1)) ;;
  esac
}

echo "--- NonInteractive Cmd_load highlighting vs agda 2.9.0"

check AccData 'module AccData where

data N : Set where
  z : N
  s : N → N

plus : N → N → N
plus z     m = m
plus (s n) m = s (plus n m)
'

# A signature far from its definition: the nicifier puts everything in
# between in one mutual block, so the signature is highlighted *after* the
# definition is checked and its kind is `function`, not `postulate`.
check AccSignatureLater 'module AccSignatureLater where

g : Set₁

module M (A : Set) where
  h : Set
  h = A

g = Set
'

check AccModuleInMutual 'module AccModuleInMutual where

record R : Set₁ where
  field x : Set

g : Set₁

module M (r : R) where
  open R r
  f = x

g = R
'

check AccPatternSynonym 'module AccPatternSynonym where

data N : Set where
  z : N
  s : N → N

pattern two = s (s z)

f : N → N
f two       = z
f z         = two
f (s z)     = z
f (s (s (s n))) = n
'

# Refused: `CoverageNoExactSplit` is highlighted (as `catchallclause`) even
# though the warning is off by default (`Warnings.hs:154`, issue #6994), so a
# load that raised any warning refuses.
check AccNonExactSplit 'module AccNonExactSplit where

data N : Set where
  z : N
  s : N → N

pattern two = s (s z)

f : N → N
f two = z
f n   = two
'

check AccOperatorAndFixity 'module AccOperatorAndFixity where

data N : Set where
  z : N
  s : N → N

infixl 6 _+_
_+_ : N → N → N
z   + m = m
s n + m = s (n + m)
'

check AccSyntaxDecl 'module AccSyntaxDecl where

postulate
  A : Set
  P : (A → A) → Set

syntax P (λ x → e) = every x , e
'

check AccWhereAndLambda 'module AccWhereAndLambda where

data N : Set where
  z : N
  s : N → N

f : N → N
f n = g n
  where
  g : N → N
  g = λ m → s m
'

check AccLetAndRecordModule 'module AccLetAndRecordModule where

record R : Set₁ where
  field
    A : Set
  B : Set
  B = A

f : Set → Set
f X = let Y = X in Y
'

check AccImportBuiltin 'module AccImportBuiltin where

open import Agda.Builtin.Bool

not : Bool → Bool
not true  = false
not false = true
'

check AccNoModuleHeader 'data N : Set where
  z : N

f : N → N
f z = z
'

# A scope-checker warning is highlighted where it is raised (`highlightWarning`),
# before the token highlighting; the status is still "Checked" (`miWarnings`
# holds the error warnings only).
check AccEmptyBlocks 'module AccEmptyBlocks where

postulate

private

X : Set₁
X = Set
'

# `shadowingTelHighlighting`: every occurrence but the last, oldest first.
check AccShadowing '{-# OPTIONS --warning ShadowingInTelescope #-}
module AccShadowing where

postulate
  F : (A B A : Set) → Set
'

# Refused: a type-checker warning (here `UnreachableClauses`), whose
# highlighting is not ported.
check AccTCWarning 'module AccTCWarning where

data N : Set where
  z : N

f : N → N
f z = z
f z = z
'

# Refused: a rejected load prints the error's highlighting.
check AccRejected 'module AccRejected where

x : Set
x = Set
'

# Refused: an overloaded constructor's highlighting comes from
# `stDisambiguatedNames`, which is not recorded.
check AccAmbiguousConstructor 'module AccAmbiguousConstructor where

data A : Set where
  c : A

data B : Set where
  c : B

f : A
f = c
'

# Record expressions.
check AccRecordExpression 'module AccRecordExpression where

record R : Set₁ where
  field A : Set

r : R
r = record { A = Set }
'

# `Interactive`: `traceCall` adds `typechecks` chunks while checking, which are
# not produced; a load of imports and opens only makes no highlighted call, so
# its transcript is the `NonInteractive` one.
check AccInteractiveImportsOnly 'module AccInteractiveImportsOnly where

open import Agda.Builtin.Bool
import Agda.Builtin.Nat
' Interactive

check RefInteractiveDefinition 'module RefInteractiveDefinition where

X : Set₁
X = Set
' Interactive

# A file module written `module _ where`, imported: its name is highlighted
# with the file's beginning as the binding site (upstream names it after the
# file).
mkdir -p "$D"
printf 'module _ where\n\npostulate A : Set\n' > "$D/AnonImported.agda"
check AccImportAnonymousModule 'module AccImportAnonymousModule where

open import AnonImported
'

echo
if [ "$bad" -ne 0 ]; then
  echo "load-highlighting-oracle: $bad row(s) failed"
  exit 1
fi
echo "load-highlighting-oracle: all rows hold against agda 2.9.0"

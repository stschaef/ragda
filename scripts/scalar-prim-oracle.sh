#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# The `mkPrimFun1`/`mkPrimFun2` rows of `Agda.TypeChecking.Primitive`'s
# `primitiveFunctions` -- the `Agda.Builtin.{Char,Word,String}` primitives --
# checked against real `agda` 2.9.0.
#
#   scripts/scalar-prim-oracle.sh [path-to-ragda]
#
# # Why this suite evaluates instead of loading
#
# A primitive's reduction body is *trusted arithmetic the conversion checker
# believes*.  A wrong `primCharToNat` is not a type error: it silently makes
# the checker compute a false equality, and a `T true = Unit; T false = Empty`
# style program then typechecks something false.  A suite that only proved
# `Agda.Builtin.Char` loads would pass with every body returning `0`.
#
# So every row is a *propositional equation between literals*.  Each comes in
# a twin pair built from the same call:
#
#   AccCharToNat   primCharToNat 'a' == 97     must typecheck under both
#   RejCharToNat   primCharToNat 'a' == 98     must be refused by both
#
# The pair is what makes the suite a must-fail in both directions.  An
# implementation that refuses the primitive outright, or one whose body goes
# stuck, fails every `Acc` row; one that fires with the wrong value fails the
# matching `Rej` row (and usually its `Acc` too).  Neither half alone would do:
# an all-`Rej` suite passes with a blanket refusal, and an all-`Acc` suite
# passes with a body that returns whatever it is compared against -- which is
# not as silly as it sounds, since `refl` at a *stuck* term also typechecks
# when both sides are the same stuck term (see `AccNeutral`/`RejNeutral`).
#
# # The rows that are not decoration
#
# Most of these are chosen because the plausible wrong implementation gets
# them wrong and gets everything else right:
#
# * `IsDigitArab` (U+0667 ARABIC-INDIC DIGIT SEVEN).  `Data.Char.isDigit` is
#   ASCII-only; every Unicode-aware spelling -- Rust's `char::is_numeric`, a
#   general-category `Nd` test -- says `True`.  `IsHexG`, `IsAscii80` and
#   `IsLatin1100` are the same test for the other ASCII-only predicates.
# * `IsPrintSoft` (U+00AD SOFT HYPHEN, category `Cf`).  `!c.is_control()`
#   accepts it and `Data.Char.isPrint` does not.  This is the exact character
#   that caught the lexer's own `isPrint` (`crates/agda-syntax/src/unicode.rs`).
# * `ToUpperSharp` (U+00DF SHARP S).  `toUpper` fixes it because its uppercase
#   is two characters; Rust's `to_uppercase().next()` yields `'S'`.
# * `NatToCharMod` and `NatToCharSur`.  `integerToChar` is
#   `replaceSurrogateCodePoint . toEnum . fromIntegral . (`mod` 0x110000)`:
#   1114112 wraps to U+0000, and 55296 -- a surrogate, which Rust's `char`
#   cannot even represent -- becomes U+FFFD.  An implementation that clamped,
#   saturated or errored differs on both.
# * `WordWrap` / `WordMax`.  `fromIntegral :: Nat -> Word64` is the
#   mathematical `n mod 2^64`, so 2^64 becomes 0 and 2^64-1 survives.
# * `ToList` / `RejToList`.  `buildList` is a `foldr`; the `Rej` twin is the
#   same two characters in the other order, so a `foldl` passes a
#   contents-only check and fails here.
# * `ShowCharQuot` / `ShowStringQ`.  `showChar'` escapes `"` *regardless of
#   printability*, which is the one clause `render_lit_char` did not have
#   before this suite existed -- `pretty (LitChar '"')` printed `'"'` where
#   upstream prints `'\"'`.  Found by this row.
# * `EscSO` / `EscSOH` / `EscDecimal` pin `protectEsc`, the `\&` that keeps
#   `\SO` followed by `H` from reading back as `\SOH`.  That code was written
#   when these renderings were only error text -- `literal.rs`'s header said
#   in so many words that the disambiguation was "omitted", which was already
#   false -- and `primShowString` turns it into a `String` a program computes
#   with.  The three come as pairs from both sides: `EscSO` needs the `\&`,
#   `EscSOH` needs its *absence* (so an unconditional `\&` fails), and
#   `EscDecimal` additionally pins that a non-printable above `\DEL` prints as
#   a decimal code point and not a hex one.
# * `AccIsLowerT` / `RejIsLowerT` use the `T` discriminator rather than `==`,
#   so they fail if the primitive is declared but never reduces to a canonical
#   `Bool` -- the failure mode a `==`-shaped row can miss when both sides are
#   the same stuck term.
# * `AccNeutral` / `RejNeutral` pin the `NoReduction` half: `primCharToNat x`
#   for a *variable* `x` must be a neutral term equal to itself and to no
#   number.  A body that fired on an unforced argument passes `RejNeutral`,
#   which is a wrong accept; one that raised an error instead of going stuck
#   fails `AccNeutral`.
#
# # The prelude is self-contained, and has to be
#
# `scalar-prim-oracle/prelude.inc` declares `Bool`, `Nat`, `Char`, `String`,
# `Word64`, `List` and the `primitive` block itself rather than importing
# `Agda.Builtin.*`.  Two reasons, both forced: the reference `agda` cannot be
# given `-i src/data/lib/prim` (it collides with its own bundled copy and dies
# on `AmbiguousTopLevelModuleName`), and `Agda.Builtin.Char` transitively needs
# `Agda.Builtin.Nat`, which this port still refuses over `_+_`'s termination.
# A row therefore says something about the primitive and nothing else.
#
# # Verifying this suite is a must-fail
#
# Both directions were run.
#
# * Feature off -- make `crates/agda-tc/src/primitive/mod.rs`'s
#   `primitive_impl` stop delegating to `scalar::impl_for`, so every row is
#   `NotImplemented`: every `Acc` row reads OVER-REJECT, exit 1.
# * Cheap wrong version -- make `scalar::char_predicate` use Rust's
#   `char::is_numeric` for `primIsDigit` and `char::to_uppercase` for
#   `primToUpper`: `AccIsDigitArab`, `RejIsDigitArab`, `AccToUpperSharp` and
#   `RejToUpperSharp` flip, two of them to WRONG-ACCEPT, exit 1.
#
# Every non-PASS verdict fails this suite, over-rejection included: there is no
# standing over-rejection here, and tolerating one would let the suite pass
# with the whole feature deleted.  AGDA-MISMATCH is reported *ahead of*
# OVER-REJECT, because if real `agda` disagrees with the `Acc`/`Rej` naming
# then the fixture is what is wrong and not the port.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/scalar-prim-oracle"
agdarepo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

for b in "$src"/bodies/*.body; do
  stem="$(basename "$b" .body)"
  { printf 'module %s where\n\n' "$stem"
    cat "$src/prelude.inc"; printf '\n'
    cat "$b"
  } > "$work/$stem.agda"
done

fail=0
for b in "$src"/bodies/*.body; do
  stem="$(basename "$b" .body)"
  case "$stem" in
    Acc*) want=ok ;;
    Rej*) want=no ;;
    *)    printf '%-20s BAD STEM (must start Acc or Rej)\n' "$stem"; fail=1; continue ;;
  esac
  f="$work/$stem.agda"
  rm -rf "$work/_build"
  # No `-i $agdarepo/src/data/lib/prim` for `agda`: it collides with agda's own
  # bundled `prim` and every case dies on `AmbiguousTopLevelModuleName`, which
  # is a rejection for the wrong reason.  `ragda` does need it.
  agda --no-libraries -i "$work" "$f" >/dev/null 2>&1; ra=$?
  rm -rf "$work/_build"
  "$ragda" -i "$agdarepo/src/data/lib/prim" -i "$work" "$f" >/dev/null 2>&1; rr=$?
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  verdict=PASS
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  if [[ "$ok_r" != "$want" && "$verdict" != "AGDA-MISMATCH" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  fi
  [[ "$verdict" != "PASS" ]] && fail=1
  printf '%-20s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Accept/reject pairs for `{-# BUILTIN #-}`, `{-# COMPILE #-}` and
# `{-# FOREIGN #-}`, checked against real `agda` 2.9.0.
#
#   scripts/builtin-pragma-oracle.sh [path-to-ragda]
#
# A case named `Acc*` must exit 0 under *both* binaries; a case named `Rej*`
# must exit non-zero under both.  The exit *codes* are allowed to differ --
# this port refuses many things with 86 (`unimplemented`) where `agda` gives
# 42 -- because the question here is what is accepted, not how it is worded.
#
# **`AGDA-MISMATCH` outranks `OVER-REJECT` in the verdict column.**  A row
# where the reference binary disagrees with the row's own name is a bug in the
# *fixture*, and reporting it as a port failure has cost this project a whole
# afternoon more than once; so the reference is checked first and its verdict
# wins.
#
# # What this oracle is about
#
# Two halves of one wall, which is why they are one suite.
#
# ## The BUILTIN table
#
# `Rules/Builtin.hs`'s `coreBuiltins` is ~200 entries and
# `rules::builtin::find_builtin_info` answers for a deliberately small subset,
# refusing the rest with `NotImplemented`.  **The refusal is the safe state**:
# a `BUILTIN` binding tells the checker that a user-defined name *is* some
# primitive and the checker then reasons about it accordingly, so an entry
# added without its type check is a wrong accept that makes the checker
# believe a false thing about a term.
#
# So the `Rej*` half is the point, and every `Acc*` row has one:
#
#   * `RejCharWrongType`, `RejStringWrongType`, `RejIOWrongType` -- the same
#     file as their `Acc` sibling with the postulate's *type* changed and
#     nothing else.  `bindBuiltinInfo`'s `checkExpr e =<< t` is the only thing
#     standing between them and a bound CHAR whose denotation is `Set → Set`.
#     `IO` is the one of the seven new rows whose type is not `tset`, so its
#     pair is specifically an **arity** pin.
#   * `RejCharNotPostulate` -- right type, wrong `Defn`.  `Axiom{} <- theDef`,
#     else `BuiltinMustBePostulate`.
#   * `RejCharTwice` -- `DuplicateBuiltinBinding`.
#   * `RejCharLiteralWrongType` / `RejCharLiteralNoBuiltin` -- what the binding
#     *means*, from the other end.  `AccCharLiteral` type-checks `'a' : Char`
#     only because CHAR is bound; the first sibling shows the literal does not
#     check at the other base type in the prelude, the second shows it does not
#     check at all without the pragma.  Without these three rows `AccChar` only
#     proves the pragma was swallowed, not that it was believed.
#   * `RejUnportedBuiltin` (SIGMA) and `RejNoSuchBuiltin` -- the partial table
#     must stay partial and must stay loud.
#
# ## COMPILE and FOREIGN
#
# These are *backend* pragmas and this build has no backend, so the question
# is what `agda` does when typechecking with no backend loaded.  Measured
# before a line of the change was written, which is what settled the design:
#
#   $ agda --no-libraries -i . C.agda      # {-# COMPILE JS Bool = … #-}
#   exit 0, silent
#   $ agda --no-libraries -i . C.agda      # {-# COMPILE NoSuchBackend … #-}
#   exit 0, silent
#   $ agda --no-libraries -i . C.agda      # {-# FOREIGN NoSuchBackend … #-}
#   exit 0, silent
#   $ agda --no-libraries -i . C.agda      # {-# COMPILE NoSuchBackend NotAName … #-}
#   exit 0, `warning: -W[no]NotInScope`
#
# An unrecognised *backend* is not checked at all -- `addPragma` is
# `modifySignature . addCompilerPragma` and nothing more, with no validation
# and no error.  Only an unresolvable *name* is remarked on, and only as a
# benign warning.  Hence `AccCompileUnknownBackend`,
# `AccForeignUnknownBackend` and `AccCompileNotInScope`, which are `Acc`
# because that is what the reference does, not because it would be convenient.
#
# `AccCompileConstructor` is `unambiguousConOrDef`'s second arm: the pragma may
# name a constructor, not only a `Def`.
#
# A `RAGDA-FAIL` here, and in particular on any `Rej*` row, is a regression.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/builtin-pragma-oracle"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

for b in "$src"/bodies/*.body; do
  stem="$(basename "$b" .body)"
  { printf 'module %s where\n\n' "$stem"; cat "$src/prelude.inc"; printf '\n'; cat "$b"; } \
    > "$work/$stem.agda"
done

fail=0
for f in "$work"/*.agda; do
  stem="$(basename "$f" .agda)"
  rm -rf "$work/_build"
  timeout 60 agda --no-libraries -i "$work" "$f" >/dev/null 2>&1; ra=$?
  rm -rf "$work/_build"
  timeout 60 "$ragda" -i "$work" "$f" >/dev/null 2>&1; rr=$?
  case "$stem" in
    Acc*) want=ok ;;
    Rej*) want=no ;;
    *)    want=?  ;;
  esac
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  # AGDA-MISMATCH first: a fixture the reference disagrees with is a broken
  # fixture, and calling it a port bug is the mistake this ordering exists to
  # prevent.
  if [[ "$ok_a" != "$want" ]]; then
    verdict="AGDA-MISMATCH"
  elif [[ "$ok_r" != "$want" ]]; then
    verdict=$([[ "$want" == ok ]] && echo OVER-REJECT || echo WRONG-ACCEPT)
  else
    verdict=PASS
  fi
  [[ "$verdict" != PASS ]] && fail=1
  printf '%-26s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

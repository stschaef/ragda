#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# `quote`: the quotation half of reflection, checked against real `agda` 2.9.0.
#
#   scripts/quote-oracle.sh [path-to-ragda]
#
# # What is under test
#
# `quote x` in a **term** (`Rules/Term.hs:1531`, the `A.Quote` half of
# `checkExpr'`'s `A.App` arm) and `quote x` in a **pattern**
# (`ConcreteToAbstract.hs:3953`, the `AppP (QuoteP _) p` arm).  Both go through
# one `quotedName` (`TypeChecking/Quote.hs:32`), which this port spells once, as
# `agda_syntax::abstract_syntax::Expr::quoted_name`, precisely so that the two
# sides cannot drift.  The term side produces `Lit (LitQName x)` at
# `qNameType`; the pattern side produces `A.LitP (LitQName x)`.
#
# `quoteTerm`, `unquote`, `unquoteDecl` and `unquoteDef` are **not** under test:
# they are refused, and three rows at the bottom of `expect.tsv` exist to keep
# them refused.
#
# # Why the `Acc` rows are not just "it was accepted"
#
# A `Name` is opaque -- nothing in this prelude can print one, and
# `primQNameEquality` is not bound -- so an `Acc` row that only said
# `t : Name; t = quote a` would be passed by an implementation that returned
# *any* name, or a fresh meta, or the wrong one of two same-typed postulates.
# The prelude therefore carries a `T true = Unit; T false = Empty`
# discriminator and three literal-pattern readers (`isA`, `isFst`, `isMk`), and
# every `Acc*Right`/`Rej*Wrong` pair is the same body with one identifier
# changed.  `RejDefWrong` differs from `AccDefRight` in exactly the token `a`
# vs `b`.
#
# Those pairs also test the *pattern* side twice over: `isA` is itself a
# `f (quote a) = ...` clause, so an implementation that translated a pattern
# `quote a` into a fresh pattern variable would match every name, `isA (quote
# b)` would reduce to `true`, and `RejDefWrong` would be accepted.
#
# # Verifying this suite is a must-fail, in both directions
#
# Measured, 22 rows, all four states actually run:
#
#  * feature on ..... 20 PASS + 2 BLOCKED, exit 0.
#  * **term arm off** (`check_quote` replaced by the old
#    `Err(TCErr::NotImplemented("reflection"))`, pattern arm left in) .....
#    5 OVER-REJECT and 9 WRONG-TAG, exit 1.  Note that the `Rej` rows do
#    *not* flip to accepts here -- they stay rejections with the reason lost,
#    which is why the tag column exists.
#  * **pattern arm off** (the guard reverted, so the prelude's own
#    `isA (quote a) = true` no longer scope-checks) ..... every row fails;
#    the prelude is the first casualty.  That is the cheapest possible
#    demonstration that the two halves are both load-bearing.
#  * **the cheap wrong version**: the pattern arm returning a `WildP` instead
#    of a `LitQName` -- i.e. "`quote x` in a pattern matches any name", which
#    is what an implementation that treated `quote` as opaque syntax would do
#    ..... **6 WRONG-ACCEPT** (`RejDefWrong`, `RejConWrong`, `RejProjWrong`,
#    `RejPatternWildcard`, `RejPatternLiteral`, `RejPatternHidden`) with all
#    six `Acc` rows still green, exit 1.  An all-`Acc` suite would have passed
#    this; so would an all-`Rej` one.
#  * **`coerce` dropped** from `check_quote`, so the literal is returned at
#    whatever type was asked for ..... `RejType` alone becomes WRONG-ACCEPT,
#    exit 1.
#
# AGDA-MISMATCH is reported **before** OVER-REJECT: if real `agda` disagrees
# with `expect.tsv`, the fixture is what is wrong, and reading it as "the port
# is behind" is how a wrong fixture survives.
#
# # The two formerly `blocked:` rows, and the twin that established they are not mine
#
# PROMOTED 2026-10-20: pattern synonyms are now expanded (scripts/lhs-refusals-oracle.sh),
# and both rows are ordinary rows again.  The history below is kept.
#
# `AccPatternSyn` and `RejPatternSynWrong` spell the quoted name the way the
# corpus does -- `pattern `a = quote a`, then `f `a = ...` -- and `ragda` exits
# 86 on both with `reported Impossible`.  That is **not** this feature.  The
# twin is `pattern two = s (s z); isTwo two = true; isTwo _ = false`, with no
# `quote` anywhere: real `agda` accepts it and `ragda` exits 86 with the same
# `Impossible`, as it does for a pattern synonym with arguments.  A pattern
# synonym in a left-hand side does not work in this build at all; the `quote`
# inside one is irrelevant to that.
#
# So the two rows are marked `blocked:pattern-synonym-in-lhs` and counted as
# passes **only while `ragda` exits 86**.  Exit 0 is still a WRONG-ACCEPT, and
# exit 42 means the block is gone and the rows must be promoted -- the suite
# says so and fails, rather than quietly turning green with two rows that no
# longer test anything.
#
# It also means the pattern half of `quote` is pinned by the *other* rows and
# not by these: `isA` in the prelude is itself a `f (quote a) = ...` clause, so
# `AccDefRight`/`RejDefWrong` exercise a `LitQName` pattern directly, without a
# synonym in the way.
#
# The third column of `expect.tsv` is `ragda`'s `error: [...]` tag, compared
# only when non-empty and only for `no` rows.  Getting the verdict right and
# the tag wrong is the failure mode this whole feature is most exposed to --
# `CannotQuote` is a *dotted* name, and `agda_cli::typecheck::type_error_name`
# has the only arm in that file which computes a tag instead of matching a
# constructor head.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/quote-oracle"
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
while read -r stem want tag; do
  [[ -z "${stem:-}" || "${stem:0:1}" == "#" ]] && continue
  f="$work/$stem.agda"
  if [[ ! -f "$f" ]]; then
    printf '%-22s MISSING BODY\n' "$stem"; fail=1; continue
  fi
  rm -rf "$work/_build"
  # No `-i $agdarepo/src/data/lib/prim` for `agda`: it collides with agda's own
  # bundled `prim` and every case dies on `AmbiguousTopLevelModuleName`, which
  # is a rejection for the wrong reason.  `ragda` does need it.
  agda --no-libraries -i "$work" "$f" >/dev/null 2>&1; ra=$?
  rm -rf "$work/_build"
  out="$("$ragda" --no-libraries -i "$agdarepo/src/data/lib/prim" -i "$work" "$f" 2>&1)"; rr=$?
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  got_tag="$(printf '%s' "$out" | grep -o 'error: \[[^]]*\]' | head -1 | sed 's/error: \[//; s/\]//')"
  verdict=PASS
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  if [[ "${tag:-}" == blocked:* && "$verdict" != "AGDA-MISMATCH" ]]; then
    # A row this feature gets right but another, named gap stops before the
    # verdict is reached.  Exit 86 is `ragda`'s "not implemented", so it is the
    # only tolerated answer: exit 0 is still a WRONG-ACCEPT, and exit 42 means
    # the blocking gap is gone and the row must be promoted to a real one.
    case "$rr" in
      86) verdict="BLOCKED(${tag#blocked:})" ;;
      0)  verdict="WRONG-ACCEPT" ;;
      *)  verdict="UNBLOCKED-PROMOTE-THIS-ROW" ;;
    esac
    printf '%-22s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
      "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
    [[ "$verdict" == BLOCKED* ]] || fail=1
    continue
  fi
  if [[ "$ok_r" != "$want" && "$verdict" != "AGDA-MISMATCH" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  fi
  if [[ "$verdict" == "PASS" && -n "${tag:-}" && "$want" == no && "$got_tag" != "$tag" ]]; then
    verdict="WRONG-TAG(want=$tag got=${got_tag:-none})"
  fi
  [[ "$verdict" != "PASS" ]] && fail=1
  printf '%-22s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done < "$src/expect.tsv"
exit $fail

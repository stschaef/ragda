#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Accept/reject pairs for `--safe`, checked against real `agda` 2.9.0.
#
#   scripts/safe-oracle.sh [path-to-ragda]
#
# Same contract as the other six oracles: a case named `Acc*` must exit 0
# under both binaries, a case named `Rej*` must exit non-zero under both.  The
# exit *codes* may differ -- this port refuses many things with 86
# (`unimplemented`) where `agda` gives 42 -- because the question this script
# asks is what is accepted, not how it is worded.
#
# # Why `--safe` needs an oracle of its own
#
# `--safe` is the only option this build honours whose whole content is
# *rejecting* programs the default accepts.  Every other honoured flag can be
# got wrong in the over-rejecting direction, which costs a verdict; getting
# `--safe` wrong costs the guarantee the flag exists for.  So the `Rej*` half
# is one file per restriction, and each one is a program plain `agda` accepts:
#
#   RejPostulate     checkAllowedAxiom (ConcreteToAbstract.hs:2723)
#                    -> SafeFlagPostulate.  This is the one that was missing
#                    when the option gate was opened, and the only `--safe`
#                    case in all of ~/agda/test that reached exit 0.
#   RejTerminating   \
#   RejNonTerminating |
#   RejNoPositivity   |  unsafePragma (Definitions/Errors.hs:308) -> the
#   RejNoUniverseCheck|  nicifier's SafeFlag* declaration warnings, which
#   RejPolarity       |  `crate::warnings::fatal` promotes because
#   RejInjective      |  `DeclarationWarning_::is_unsafe` says so and because
#   RejNonCovering   /   they are `errorWarnings` members.
#
#   RejCompile       unsafePragma's CompilePragma arm -> PragmaCompiled, the
#                    one member of that family whose exemption is real:
#                    `Agda/Primitive/Cubical.agda` is `--safe` and carries six
#                    `COMPILE` pragmas, and upstream accepts it because
#                    `niceDecls` turns the check off inside a builtin module
#                    (ConcreteToAbstract.hs:1623).  This case is the other
#                    side of that exemption -- an ordinary user module, not
#                    under any `lib/prim` -- and it must stay exit 42.
#
#   RejTypeInType    \
#   RejRewriting      |  unsafePragmaOptions (Options/Base.hs:848) ->
#   RejAllowUnsolved  |  SafeFlagPragma, raised by `crate::pragma::read`'s
#   RejSizedTypes     |  step 3.  Four of the eighteen members, chosen so
#   RejCumulativity   |  that each is refused by a *different* clause of
#   RejInjectiveTypeConstructors
#                    /   `unsafe_pragma_options`.
#
# The `Acc*` half is not decoration.  `AccPostulateUnsafe` is byte-for-byte
# `RejPostulate` with the `{-# OPTIONS --safe #-}` line removed, so a fix that
# rejects postulates *unconditionally* -- the obvious too-strong fix, and one
# that would cost `~/agda/test/Succeed` a great many cases -- fails here
# rather than silently.  `AccPlain` is an ordinary safe module and pins that
# `--safe` did not become a blanket refusal.
#
# `RejCompile` has no `Acc` sibling for the same reason as the eight below --
# `AccCompileUnsafe`, the identical file without `--safe`, is exit 86 at this
# tip -- so on its own it could pass by refusing every `COMPILE` outright,
# which is exactly what this port did before the exemption landed.  What rules
# that out is not in this script: `crates/agda-cli/tests/exit_codes.rs` pins
# the *error name*, and pins three paths against each other -- a user module
# (`[PragmaCompiled]`), the same text under a `lib/prim` prefix (no
# `PragmaCompiled`), and the same text at a builtin *name* but outside
# `lib/prim` (`[PragmaCompiled]` again, so the anchor is load-bearing).
#
# There is deliberately **no** `Acc` sibling for the eight pragma cases, and
# the reason is worth writing down rather than rediscovering: at this tip
# `certifiable_decl`'s `D::Pragma` arm refuses *any* pragma other than
# `BUILTIN`, so a file carrying `{-# TERMINATING #-}`, `{-# INJECTIVE #-}` or
# `{-# NO_POSITIVITY_CHECK #-}` exits 86 with or without `--safe` and no such
# file can be an `Acc` case.  Measured: `AccTerminatingUnsafe` was written,
# came back RAGDA-FAIL(86) -- "the call graph has a cycle ... and
# Agda.Termination.TermCheck is not ported" -- and was removed.  Add those
# siblings when that arm is discharged; until then the `--safe` gating of the
# nicifier warnings is pinned only by `crate::warnings`'
# `without_the_pragma_the_same_file_is_not_a_safe_flag_error`.
#
# # Expected result at this tip
#
# All sixteen pass.  Any `Rej*` failure is a wrong accept and is the one
# unacceptable outcome in this project; an `Acc*` failure is an
# over-rejection, which is survivable but is still a regression.
#
# # Not covered here, and why
#
#   * `primEraseEquality`'s `SafeFlagWithoutKFlagPrimEraseEquality`
#     (`Primitive.hs:549`) is guarded by `withoutKOption`, and every flag that
#     can turn that on -- `--without-K`, `--cubical`, `--cubical-compatible`,
#     `--erased-cubical` -- is still `Effect::Unhonoured`, so the site is
#     unreachable.  When `--without-K` is honoured, add the case.
#   * `Unquote.hs:1018`'s `SafeFlagPostulate`: `unquoteDecl`/`unquoteDef`/
#     `unquoteData` are `ScopeError::Unsupported`.
#   * the coinfective `--safe` import check (`Options/Base.hs:970`):
#     `certifiable_decl`'s `D::Import` arm refuses every import, so a `--safe`
#     module cannot be certified at all if it imports anything.  That is a
#     strictly stronger refusal than the coinfective rule, and it is the
#     obligation `scripts/cert-oracle.sh`'s `AccConeOk` names.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/safe-oracle"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

fail=0
for f in "$src"/*.agda; do
  stem="$(basename "$f" .agda)"
  cp "$f" "$work/$stem.agda"
  entry="$work/$stem.agda"

  rm -rf "$work/_build"
  timeout 60 agda --no-libraries -i "$work" "$entry" >/dev/null 2>&1; ra=$?
  rm -rf "$work/_build"
  timeout 60 "$ragda" -i "$work" "$entry" >/dev/null 2>&1; rr=$?

  case "$stem" in
    Acc*) want=ok ;;
    Rej*) want=no ;;
    *)    want=?  ;;
  esac
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  verdict=PASS
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  [[ "$ok_r" != "$want" ]] && verdict="RAGDA-FAIL"
  [[ "$verdict" != PASS ]] && fail=1
  printf '%-32s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

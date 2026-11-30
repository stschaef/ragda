#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Accept/reject pairs for *certification*, checked against real `agda` 2.9.0.
#
#   scripts/cert-oracle.sh [path-to-ragda]
#
# Same contract as `scripts/instance-oracle.sh`: a case named `Acc*` must exit
# 0 under both binaries, a case named `Rej*` must exit non-zero under both.
# The exit *codes* may differ -- this port rejects many things with 86
# (`unimplemented`) where `agda` gives 42 -- because the question is what is
# accepted, not how it is worded.
#
# # Why this oracle exists, and why it is a *directory* per case
#
# `agda-cli`'s certificate is about obligations that span files.  Three of the
# four `certifiable_decl` arms kept at `crates/agda-cli/src/pipeline.rs` are
# kept because of something that happens in another module or in a *copy* of a
# definition, and neither of those is expressible in the one-file splice the
# other four oracles use:
#
#   * a module whose import cone contains an uncertified module must not be
#     certified -- `AccConeOk` / `RejConeTerm`, two files each;
#   * a module with a dropped pragma must not be certified -- `RejRewriteBad`,
#     and `RejConePragma` for the same pragma one import away;
#   * a copied datatype must have termination *actually run* on it, not merely
#     recorded as run -- `RejCopyTerm`, `RejCopyTermFun`.
#
# So a case is `cases/<Name>/`, every `.agda` in it is on the include path,
# and `<Name>.agda` is the file handed to the binaries.  `%PRELUDE%` on a line
# of its own is replaced by `Prelude.inc`.
#
# # The must-fails, and what each one catches
#
#   RejCopyTerm      -- `Fail/Issue7751`: a cycle that runs through a datatype
#                       copied by `open M Bad`.  `copy_def_` *stamps* the
#                       copy's clause `ClauseRecursive::NotRecursive` and its
#                       `funTerminates` `Just True` without any analysis
#                       having looked at it, and `audit::termination_ran`
#                       reads exactly those two fields -- so the termination
#                       row says `ran` over evidence that was manufactured by
#                       the copier.  This is the wrong accept the
#                       `D::ModuleMacro` arm was holding back.
#   RejCopyTermFun   -- the same cycle through a copied *function* rather than
#                       a copied datatype, so that a fix which special-cases
#                       `Defn::Datatype` does not pass.
#   RejCopyChoice    -- the swapped sibling of `AccCopyChoice`.  A copy made
#                       with the wrong argument is still a well-formed
#                       definition; only `T true = Unit / T false = Empty`
#                       sees *which* argument it kept.
#   RejConeTerm      -- a non-terminating function one import away.  The
#                       certificate must be revoked for the cone, not only for
#                       the file on the command line.
#   RejConePragma    -- a `{-# REWRITE #-}` `agda` rejects, one import away.
#                       `concrete_to_abstract::scope_check_pragma` drops every
#                       non-`BUILTIN` pragma in silence, so nothing downstream
#                       of the scope check could notice this one; it is caught
#                       because `crate::imports::load` runs
#                       `pipeline::front_end_certifiable` over what it loads.
#   RejConeLenient   -- an import that is ill-typed under its *own* options,
#                       imported by a module with `--type-in-type`.  Each
#                       module of the cone must be elaborated under its own
#                       `{-# OPTIONS #-}` (`Imported::options`); checking the
#                       whole cone under the importing file's was a wrong
#                       accept in this direction and, with `--safe`, in the
#                       other.
#   RejConeSafe      -- a `--safe` module importing one that is not.  `--safe`
#                       is coinfective, and `crate::imports::options_compatible`
#                       is the port of `Imports.hs`'s `checkOptionsCompatible`
#                       that refuses it.
#   RejRewriteBad    -- the same pragma in the file itself.
#   RejConeHoleNotInjective,
#   AccConeHoleRuleMissing,
#   RejConeHoleIndependentError,
#   RejConeImportError
#                    -- the holey-cone policy of `verdict_in_cone`
#                       (crates/agda-cli/src/typecheck.rs).  `HoleLib` is
#                       accepted by agda and refused here (a rule whose LHS
#                       has a level pattern with a defined atom, `m ℓ`), and
#                       the refused pragma takes `fz` with it.  (It was a
#                       primitive rule head, a projection LHS, then a path
#                       elimination, until those were ported.)
#                       Must-fail (2026-11-27, level-atom HoleLib): the
#                       Checked arm keeping its certificate turns
#                       RejConeHoleNotInjective into exit 0.
#                       Must-fails (2026-10-29): making the Checked arm keep
#                       its certificate turns RejConeHoleNotInjective into an
#                       exit 0 (WRONG ACCEPT: `f` stays injective without `fz`)
#                       along with the five RejCone* rows above; letting every
#                       Error through turns AccConeHoleRuleMissing and
#                       RejConeHoleIndependentError into 42 (pinned 86);
#                       dropping the "first hole is a type error" exception
#                       turns RejConeImportError into 86 (pinned 42).
#   RejOpenMutual    -- `Fail/Issue8144Data`: `open D` inside a `mutual` block,
#                       where upstream has not created `D`'s module yet.
#   RejBuiltinPrimTerm,
#   RejBuiltinPrimCover
#                    -- the two ways `{-# BUILTIN NATPLUS _+_ #-}` can be
#                       written over a definition that should not be admitted:
#                       one that does not terminate and one that does not cover.
#                       Both must stay rejected now that
#                       `PrimitiveData::covered` exists, because that flag says
#                       only that the *coverage* check ran, and only when it
#                       answered `Covered`.  See `AccBuiltinPrimCover`.
#
# # The must-fail for `AccBuiltinPrimCover`
#
# `AccBuiltinPrimCover` is the `Acc` row that a removal of
# `PrimitiveData::covered` flips.  Verified 2026-09-16 by forcing the audit's
# `Defn::Primitive` arm to refuse unconditionally (`if true || !p.covered`),
# rebuilding and re-running: the row went `RAGDA-FAIL (86)` and every other row
# stayed `PASS`.  Its `Rej*` siblings do *not* flip, which is the point of
# having all three -- an all-`Rej` suite cannot tell a working flag from a
# blanket refusal.
#
# The `Acc*` half is not decoration: every one of them is a program `agda`
# accepts that a *too strong* fix to one of the above would start rejecting.
# `AccOpenSigThenDef` in particular is the ordinary forward-declared datatype,
# which is what breaks if the data module is moved to the wrong place.
#
# # Expected result at this tip
#
# **All nineteen pass, and this script exits 0.**  `AccConeOk` was a RAGDA-FAIL
# on purpose for as long as `certifiable_decl`'s `D::Import` arm refused any
# file with an import; it went green when the arm opened, and the three things
# that discharged it are listed at that arm in
# `crates/agda-cli/src/pipeline.rs`:
#
#   1. `crate::typecheck::check_cone` type-checks and audits the cone;
#   2. `crate::imports::load` reads each loaded module's own
#      `{-# OPTIONS #-}`, checks it under them, and compares them with the
#      importer's (`checkOptionsCompatible`);
#   3. `crate::pipeline::front_end_certifiable` runs over each loaded module.
#
# One premise of the old argument was false and cost a sweep to find: with
# `-i .../lib/prim` on the include path — which every sweep and
# `scripts/score.sh` pass — `concrete_to_abstract`'s `importPrimitives` probe
# *does* put `Agda.Primitive` in every file's cone, so its
# `--cubical-compatible` header sank both corpora to exit-0 = 0 the first time
# the arm opened.  What discharges it is a vacuity theorem rather than an
# exemption: see `crate::imports::unhonoured_is_vacuous`.
#
# A RAGDA-FAIL here, and in particular any `Rej*` one, is a regression.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/cert-oracle"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"
# ragda needs the primitive library on its path for `Agda.Builtin.*`; the
# reference `agda` finds its own and must not be given this one.
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

fail=0
for d in "$src"/cases/*/; do
  stem="$(basename "$d")"
  case_dir="$work/$stem"
  mkdir -p "$case_dir"
  for f in "$d"*.agda; do
    # `%PRELUDE%` on a line of its own becomes `Prelude.inc`.
    awk -v p="$src/Prelude.inc" '
      /^%PRELUDE%$/ { while ((getline l < p) > 0) print l; close(p); next }
      { print }' "$f" > "$case_dir/$(basename "$f")"
  done

  entry="$case_dir/$stem.agda"
  if [[ ! -f "$entry" ]]; then
    printf '%-20s NO-ENTRY (expected %s.agda)\n' "$stem" "$stem"
    fail=1
    continue
  fi

  rm -rf "$case_dir/_build"
  timeout 60 agda --no-libraries -i "$case_dir" "$entry" >/dev/null 2>&1; ra=$?
  rm -rf "$case_dir/_build"
  timeout 60 "$ragda" -i "$case_dir" -i "$prim" "$entry" >/dev/null 2>&1; rr=$?
  # A second, warm run: the first wrote whatever interfaces it certified, and
  # an interface must never turn a verdict into a different one.
  timeout 60 "$ragda" -i "$case_dir" -i "$prim" "$entry" >/dev/null 2>&1; rw=$?

  case "$stem" in
    Acc*) want=ok ;;
    Rej*) want=no ;;
    *)    want=?  ;;
  esac
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  verdict=PASS
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  # `ragda-exit` pins ragda's exact exit code: an `Acc*` row this build must
  # refuse (86, never 0 and never 42), or a `Rej*` row whose 42-versus-86 is
  # the point (the holey-cone rows).  Otherwise only accept/reject counts.
  pin="$(cat "$d/ragda-exit" 2>/dev/null)"
  if [[ -n "$pin" ]]; then
    [[ "$rr" != "$pin" ]] && verdict="RAGDA-FAIL(want $pin)"
  else
    [[ "$ok_r" != "$want" ]] && verdict="RAGDA-FAIL"
  fi
  [[ "$rw" != "$rr" ]] && verdict="WARM-DIFFERS($rw)"
  [[ "$verdict" != PASS ]] && fail=1
  printf '%-20s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Accept/reject pairs for the *implicit* `Agda.Primitive` import, checked
# against real `agda` 2.9.0.
#
#   scripts/prim-oracle.sh [path-to-ragda]
#
# Same contract as `scripts/cert-oracle.sh`, whose runner this is a copy of: a
# case named `Acc*` must exit 0 under both binaries, a case named `Rej*` must
# exit non-zero under both.  The exit *codes* may differ -- this port rejects
# many things with 86 (`unimplemented`) where `agda` gives 42 -- because the
# question is what is accepted, not how it is worded.  A case is a
# *directory*, like `cert-oracle`'s, because `RejConeLevelUniverse` needs two
# files.
#
# # What this oracle is about
#
# `importPrimitives` (`ConcreteToAbstract.hs:1594`) prepends
#
#     open import Agda.Primitive using (Set)      -- plus Prop, SSet
#
# to every file, unless `optImportSorts` is off.  Upstream does it by building
# that concrete declaration and handing it to `scopeCheckDeclarations`, so it
# goes down `scopeCheckImport` and gets `bindQModule` for free -- which is
# what makes a *later* `open Agda.Primitive` in the same file resolve.  This
# port opens the module directly (it has to: it has a synthesised fallback for
# when the primitive library is not on the include path, and that fallback has
# no concrete `import` to check), so it has to do the binding itself, and for
# a long time it did not.  `AccOpenPrim` is the one-line repro.
#
# # The must-fails, and what each one catches
#
#   RejPrimNameNotOpened -- the soundness pin.  The implicit using-list is
#                        `(Prop; Set; SSet)` and nothing else, so `Level` must
#                        NOT be in scope in a file that never opened the
#                        module.  Binding the module *name* must not bind its
#                        contents; a fix that opened `Agda.Primitive`
#                        wholesale instead of binding the name would pass
#                        every `Acc*` case here and fail this one.
#   RejNoLoadPrimOpen  -- `{-# OPTIONS --no-load-primitives #-}` and then
#                        `open Agda.Primitive`.  `optImportSorts =
#                        collapseDefault . _optImportSorts && optLoadPrimitives`
#                        (`Base.hs:432`), so a module that opted out must see
#                        neither the names nor the module name.  `agda` gives
#                        `[NoSuchModule]`.
#   RejNoLoadPrimSet   -- the same opt-out seen through a name: `Set` is
#                        `[NotInScope]`.
#   RejNoImportSortsOpen -- the other conjunct on its own.
#   RejDoubleBuiltin   -- `Agda.Primitive` carries `{-# BUILTIN LEVEL Level #-}`,
#                        so binding LEVEL again is
#                        `[DuplicateBuiltinBinding]`.  A port that brought the
#                        module into scope without bringing its builtins along
#                        would accept this.
#   RejSafeNoLoadPrim  -- `test/Fail/Issue6244`: the file's own OPTIONS
#                        conflict with getting `Agda.Primitive` at all.
#                        `--no-load-primitives` is in `unsafePragmaOptions`, so
#                        `--safe` refuses it with `[SafeFlagPragma]`.
#   RejConeLevelUniverse -- `--level-universe` is coinfective
#                        (`infectiveCoinfectiveOptions`, `Base.hs:976`).
#                        `Agda.Primitive` carries it and satisfies the demand;
#                        the *explicit* import in the same file does not, and
#                        must still be `[CoInfectiveImport]`.  The implicit
#                        load must not have disarmed `checkOptionsCompatible`.
#                        Note what changed here when `bindQModule` landed: this
#                        case used to reject at 42, on the `open
#                        Agda.Primitive` line, which is to say it was passing
#                        for the wrong reason.  It now rejects at 86 with
#                        `crate::imports::options_compatible`'s own words
#                        ("--level-universe is not used by the import"), which
#                        is the reason the case was written for.
#
# The `Acc*` half is not decoration.  `AccNoOpenSet` is the default path that
# every file in the corpus takes and is what breaks if the sorts move;
# `AccPrimSafe` and `AccPrimLevelUniverse` are the coinfective options
# `Agda.Primitive`'s own header satisfies, and they break if the implicit
# import ever stops being checked under the imported module's own OPTIONS;
# `AccQualPrim` is `scopeLookup'` step 3, a qualified name reached *through*
# `scopeImports` rather than through an `open`.
#
# # Agda_datadir
#
# Set for *both* binaries, to `$AGDA_REFERENCE_REPO/src/data`, so that the two
# read the same `Agda/Primitive.agda`.  That is the variable `Paths_Agda`
# reads and `libToTCM` turns into `<datadir>/lib/prim` on the include path, and
# it is how `crate::imports` finds the primitive library too.  Do NOT reach
# for `-i .../lib/prim` on the reference binary instead: it collides with
# `agda`'s own bundled copy and every case dies on
# `[AmbiguousTopLevelModuleName]`.
#
# A RAGDA-FAIL here, and in particular any `Rej*` one, is a regression.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/prim-oracle"
agda_repo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

export Agda_datadir="$agda_repo/src/data"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

fail=0
for d in "$src"/cases/*/; do
  stem="$(basename "$d")"
  case_dir="$work/$stem"
  mkdir -p "$case_dir"
  cp "$d"*.agda "$case_dir/"

  entry="$case_dir/$stem.agda"
  if [[ ! -f "$entry" ]]; then
    printf '%-22s NO-ENTRY (expected %s.agda)\n' "$stem" "$stem"
    fail=1
    continue
  fi

  rm -rf "$case_dir/_build"
  timeout 60 agda --no-libraries -i "$case_dir" "$entry" >/dev/null 2>&1; ra=$?
  rm -rf "$case_dir/_build"
  timeout 60 "$ragda" -i "$case_dir" "$entry" >/dev/null 2>&1; rr=$?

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
  printf '%-22s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

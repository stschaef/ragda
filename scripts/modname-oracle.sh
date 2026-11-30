#!/usr/bin/env bash
# `checkModuleName` (Interaction/FindFile.hs:227): a module's qualified name
# against the file's place under the include directories, for the file on
# the command line (Imports.hs:710) and for an import
# (ConcreteToAbstract.hs:1542, :1560).  Acc* must exit 0 under both ragda and
# agda 2.9.0, Rej* non-zero under both, and AGDA-MISMATCH is reported first.
# Rows also report the [ErrorName] each side printed; a Rej row whose ragda
# name differs from agda's is NAME-MISMATCH (a failure).
#
# Each row is NAME|include-args|file, run from scripts/modname-oracle.  The
# headline wrong accepts closed here are RejNotUnderPrefix and
# RejNotUnderPrefixRoot: X/Foo.agda declaring `module A.Foo` used to exit 0
# because only the header's LAST component was compared with the file name.
# RejImportAmbiguous is the import-side twin of a first-root-only search:
# A.Foo exists under both include directories.  RejUserBuiltinName* is a
# user file named Agda.Builtin.Bool: upstream's include path always ends in
# its primitive library, which holds that module too, so it is ambiguous;
# the NoPrim row checks ragda knows that without `-i lib/prim`.
#
# Rows are NAME|include-args|file[|noprim].
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
cd "$here/modname-oracle" || exit 1
rows=(
  "AccPlaced|-i tree|tree/A/Foo.agda"
  "AccImport|-i tree|tree/UseFoo.agda"
  "AccHeaderless|-i tree|tree/Head.agda"
  "RejImportFalse|-i tree|tree/UseFooFalse.agda"
  "RejWrongPrefix|-i tree|tree/A/Bar.agda"
  "RejNotUnderPrefix|-i tree/X|tree/X/Foo.agda"
  "RejNotUnderPrefixRoot|-i .|tree/X/Foo.agda"
  "RejOtherFile|-i tree|tree/X/Foo.agda"
  "RejWrongLast|-i tree|tree/A/Baz.agda"
  "RejHeaderlessNested|-i tree|tree/A/Head2.agda"
  "RejImportUnexpected|-i tree|tree/Imp.agda"
  "RejImportOtherFile|-i tree|tree/ImpOther.agda"
  "RejImportAmbiguous|-i tree -i tree2|tree/UseFoo.agda"
  "RejUserBuiltinName|-i tree|tree/Agda/Builtin/Bool.agda"
  "RejUserBuiltinNameNoPrim|-i tree|tree/Agda/Builtin/Bool.agda|noprim"
  "AccDigitPlaced|-i tree|tree/A/2Foo.agda"
  "AccDigitImport|-i tree|tree/UseDigit.agda"
  "RejDigitWrongLast|-i tree|tree/A/2Bar.agda"
  "RejDigitTypeError|-i tree|tree/A/3Foo.agda"
)
errname() { grep -o 'error: \[[A-Za-z]*\]' | head -1 | sed 's/error: \[\(.*\)\]/\1/'; }
bad=0
for row in "${rows[@]}"; do
  IFS='|' read -r n incs f mode <<<"$row"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  # `noprim`: ragda gets no `-i lib/prim`, so it must know from
  # `builtinModules` alone that upstream's primitive library holds the name.
  pinc="-i $prim"; [ "${mode:-}" = noprim ] && pinc=""
  # shellcheck disable=SC2086
  ao=$(systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries $incs "$f" 2>&1); a=$?
  # shellcheck disable=SC2086
  ro=$(env -u Agda_datadir "$ragda" --ignore-interfaces --no-write-interfaces \
    --no-default-libraries $incs $pinc "$f" 2>&1); r=$?
  an=$(printf '%s' "$ao" | errname); rn=$(printf '%s' "$ro" | errname)
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" != "$want" ] && [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  elif [ "$rv" != "$want" ]; then verdict=OVER-REJECT; bad=1
  elif [ "$want" = no ] && [ "$an" != "$rn" ]; then verdict=NAME-MISMATCH; bad=1
  else verdict=PASS
  fi
  printf "%-24s agda=%-3s %-30s ragda=%-3s %-30s %s\n" "$n" "$a" "$an" "$r" "$rn" "$verdict"
done
exit $bad

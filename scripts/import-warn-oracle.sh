#!/usr/bin/env bash
# The warnings of a run that FAILS, against agda 2.9.0, word for word.
#
# When the main module is rejected, `runTCMPrettyErrors` (Main.hs:461) prints
# every warning accumulated up to the error, then the error (`s2s ++ [ s1 ]`):
#
# * ImpFail: `D` imports `A`, `Foo.C` and `B`; `B` has an empty `private`
#   block (EmptyPrivate, a nicifier warning) and `D` then fails with
#   UnequalTerms.  An import's warnings are printed as the import is checked
#   (`withMsgs`, Imports.hs:1374), under the frame `when scope checking the
#   declaration open import B` of the statement whose scope check loaded it
#   (`createInterface` runs inside it), and once more in the final block.
#   Run at -j1 and -j4 (a worker checks `B`; the main run's block still
#   carries the frame).
# * OwnFail: the main module's own warning, then its error.  The module's
#   own `reportWarningsForModule` does not run (the error escapes `withMsgs`),
#   so the warning is printed once.
#
# Compared: exit codes (both must be non-zero) and the stdout, line for line,
# with the `(k/n) ` prefixes, the indentation and the `Checking`/`Finished`/
# `Loading` lines taken out (agda's depend on its interface cache; the
# ordering of those lines is par-oracle's business).  The verdict is
# unchanged by any of it: this is text.
#
# Verdicts: PASS; AGDA-MISMATCH (agda accepts: the row is wrong);
# WRONG-ACCEPT (ragda exits 0); TEXT (the first differing lines are shown).
#
# Must-fail: a ragda that drops the accumulated warnings on a failed run
# (`warnings::on_success_with_imports` returning a `Failed` outcome as it
# came), or that leaves the importer's frame off (`Imported::imported_from`
# `None`), prints a different stdout: TEXT.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
ragda="${RAGDA:-$root/target/release/ragda}"
cases="$here/import-warn-oracle/cases"
mkdir -p "$root/target"
work="$(mktemp -d "$root/target/import-warn-oracle.XXXXXX")"
[ -n "${KEEP:-}" ] || trap 'rm -rf "$work"' EXIT
bad=0
norm() {
  sed -E 's/^\( *[0-9]+\/[0-9]+\) //; s/^ +//' "$1" |
    grep -vE '^(Checking|Finished|Loading) ' |
    sed -E "s|$work/[a-z0-9]+/||g"
}
row() { # name file jobs
  local n="$1" file="$2" j="$3" who
  for who in agda ragda; do
    rm -rf "$work/$who" "$work/$who.cache"; cp -r "$cases/$n" "$work/$who"; mkdir -p "$work/$who.cache"
    if [ $who = agda ]; then
      ( cd "$work/agda" && systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=10G \
          agda "-j$j" "$file" >"$work/agda.out" 2>&1 ); echo $? >"$work/agda.exit"
    else
      ( cd "$work/ragda" && RAGDA_IFACE_DIR="$work/ragda.cache" systemd-run --user --scope -q \
          --slice=ragda.slice -p MemoryMax=4G "$ragda" "-j$j" "$file" \
          >"$work/ragda.out" 2>"$work/ragda.err" ); echo $? >"$work/ragda.exit"
    fi
  done
  local a r
  a=$(cat "$work/agda.exit"); r=$(cat "$work/ragda.exit")
  if [ "$a" -eq 0 ]; then verdict=AGDA-MISMATCH
  elif [ "$r" -eq 0 ]; then verdict=WRONG-ACCEPT
  elif ! diff <(norm "$work/agda.out") <(norm "$work/ragda.out") >"$work/diff"; then verdict=TEXT
  else verdict=PASS
  fi
  [ "$verdict" = PASS ] || bad=1
  printf '%-10s -j%s agda=%-3s ragda=%-3s %s\n' "$n" "$j" "$a" "$r" "$verdict"
  [ "$verdict" = TEXT ] && head -8 "$work/diff" | sed 's/^/    /'
}
row ImpFail src/D.agda 1
row ImpFail src/D.agda 4
row OwnFail M.agda 1
exit $bad

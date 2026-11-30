#!/usr/bin/env bash
# Cold / write / warm parity for loading *imported* modules from interfaces.
#
# For every case, three runs against a fresh interface cache:
#
#   cold   --ignore-interfaces          (no interface read or written)
#   write  (default)                    writes an image for every module of the
#                                       cone that certifies; the file's own
#                                       image is then deleted
#   warm   (default)                    the file is checked again, its imports
#                                       answered out of their images
#
# and requires write == cold and warm == cold in exit code, stdout and stderr
# (minus the `ragda: -v:` trace lines, and with the counts in an exit-86
# `ragda: unimplemented:` line masked; see `run`).
# The warm run's trace is also counted: how many imports came from an image.
# A fixture may also name, in `standalone`, files that must exit alone (cold,
# fresh cache) exactly as Main does: main-vs-import parity (see below).
# A fixture with an `agda-parity` file is also run by agda 2.9.0, and the cold
# run must match it in exit (zero or not) and `error: [Tag]`; an agda
# rejection that the warm run accepts is WRONG-ACCEPT(warm).
#
# NamedBinder{,Rej,RejLhs}: `f : {x = y : Nat} → Nat` -- a domain whose name
# (`x`) is not its binder (`y`).  Must-fail: d34e533c wrote the first
# ARENA_NAMED_NAMES index as 0 == SENTINEL, so the name came back NONE and
# `dom_label` fell back to `y`: NamedBinderRej{,Lhs} WRONG-ACCEPT(warm),
# NamedBinder FAIL(warm).  NamedDomains passed throughout, since its names
# equal its binders.
# NamedImports{,Rej*}: the audit of every other name an importer matches
# against an imported definition -- constructor arguments and parameters, a
# named constructor pattern, record fields (expression and copatterns), module
# parameters, generalised variables, a second named-domain pair.  All agree
# with agda; under the d34e533c encoding NamedImports is FAIL(warm) and
# NamedImportRejBinder WRONG-ACCEPT(warm), the rest unaffected.
# NamedImportRejField is refused (86) where agda says UnsolvedMetaVariables.
#
# A case is one of
#   fixture:<Name>       scripts/iface-import-parity/cases/<Name>/Main.agda
#   corpus:<rel-path>    a file under ~/agda/test, run as sweep-corpora.sh does
#                        (`-i src/data/lib/prim -i test -i <dir>` plus .flags)
#   cubical:<Module>     a module of $CUBICAL_ROOT, which must be set and must
#                        be a SCRATCH copy of ~/cubical (never ~/cubical
#                        itself: there is no default); without one the case
#                        is a BAD-CASE row and the run fails.  Run as
#                        `-i <root> -i <prim>`
# With no arguments the case list is scripts/iface-import-parity/cases.txt;
# `-f <file>` reads one from <file> instead.
#
# Nothing is written outside a temporary directory: RAGDA_IFACE_DIR points the
# cache there, so no `_build` appears in a corpus or in the cubical checkout.
# Every run is capped under ragda.slice.
#
# Exit 0 iff every case passes.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

run() { # run <cache> <outprefix> <cwd> <args...>
  local cache=$1 out=$2 cwd=$3; shift 3
  ( cd "$cwd" && RAGDA_IFACE_DIR="$cache" systemd-run --user --scope -q \
      --slice=ragda.slice -p MemoryMax=4G -p RuntimeMaxSec=300 \
      "$ragda" "$@" >"$out.out" 2>"$out.err" ); echo $? >"$out.exit"
  # The `-v` trace describes what each run did, and an exit-86 line is this
  # build's own diagnostic, whose counts (metavariables made, definition slots
  # filled) describe how the cone was obtained rather than the program.  Both
  # are masked; everything Agda itself would print is compared byte for byte.
  grep -v '^ragda: -v: ' "$out.err" | sed '/^ragda: unimplemented:/s/[0-9][0-9]*/N/g' >"$out.err.f" || true
  # So are chaseMsg's `Checking M (file).` lines (Interaction/Imports.hs:1266,
  # verbosity 1): a module answered from its interface is not checked and
  # does not say so, in agda as here, so they differ cold and warm by design.
  # (-v0 would silence them, but the callers pass -v1 for the trace above.)
  grep -v -E '^ *Checking .*\)\.$' "$out.out" >"$out.out.f" || true
  mv "$out.out.f" "$out.out"
}

same() { # same <a> <b>: exit, stdout, filtered stderr
  cmp -s "$1.exit" "$2.exit" && cmp -s "$1.out" "$2.out" && cmp -s "$1.err.f" "$2.err.f"
}

cases=("$@")
list="$here/iface-import-parity/cases.txt"
if [ ${#cases[@]} -eq 2 ] && [ "${cases[0]}" = -f ]; then
  list="${cases[1]}"; cases=()
fi
if [ ${#cases[@]} -eq 0 ]; then
  mapfile -t cases < <(grep -v '^\s*#' "$list" | grep -v '^\s*$')
fi

bad=0; n=0
for c in "${cases[@]}"; do
  n=$((n + 1))
  kind=${c%%:*}; what=${c#*:}
  t="$work/$n"; mkdir -p "$t/cache"
  case "$kind" in
    fixture)
      cp -r "$here/iface-import-parity/cases/$what" "$t/src"
      cwd="$t/src"; args=(-i . -i "$prim" Main.agda) ;;
    corpus)
      cwd="${AGDA_REFERENCE_REPO:-$HOME/agda}"
      flags=()
      ff="test/${what%.agda}.flags"
      [ -f "$ff" ] && read -r -a flags <"$ff"
      args=(-i src/data/lib/prim -i test -i "test/$(dirname "$what")" "${flags[@]}" "test/$what") ;;
    cubical)
      # The ~/cubical test is textual (realpath -s -m touches nothing), and
      # comes before anything that would stat the directory.
      if [[ -z "${CUBICAL_ROOT:-}" \
            || "$(realpath -s -m "$CUBICAL_ROOT")" == "$(realpath -s -m "$HOME/cubical")" \
            || ! -f "${CUBICAL_ROOT}/cubical.agda-lib" ]]; then
        echo "BAD-CASE $c: CUBICAL_ROOT must name a scratch copy of ~/cubical"; bad=1; continue
      fi
      cwd="$CUBICAL_ROOT"
      args=(-i "$cwd" -i "$prim" "Cubical/$(echo "$what" | tr . /).agda") ;;
    *) echo "BAD-CASE $c"; bad=1; continue ;;
  esac
  run "$t/cache" "$t/cold" "$cwd" --ignore-interfaces "${args[@]}"
  run "$t/cache" "$t/write" "$cwd" -v1 "${args[@]}"
  # The file's own image, so that the warm run checks it again.
  own=$(grep '^ragda: -v: import.iface: wrote ' "$t/write.err" | grep -v ' for import ' \
        | sed 's/^ragda: -v: import.iface: wrote \(.*\.agdai\) (.*/\1/' | head -1)
  [ -n "$own" ] && rm -f "$own"
  wrote=$(grep -c ' for import .*bytes)' "$t/write.err")
  run "$t/cache" "$t/warm" "$cwd" -v1 "${args[@]}"
  loaded=$(grep -c 'import.iface: .*: loaded from ' "$t/warm.err")
  verdict=PASS
  if ! same "$t/cold" "$t/write"; then verdict="FAIL(write)"; fi
  if ! same "$t/cold" "$t/warm"; then verdict="FAIL(warm)"; fi
  # A fixture may list, in `expect-loaded`, imports the warm run must answer
  # out of their interfaces.  An image written "not importable" is re-checked
  # from source by every importer, which changes no verdict and so passes
  # every comparison above: only this notices it.
  notloaded=()
  if [ "$kind" = fixture ] && [ -f "$t/src/expect-loaded" ]; then
    while read -r m; do
      [ -z "$m" ] && continue
      grep -qF "import.iface: $m: loaded from " "$t/warm.err" || notloaded+=("$m")
    done < "$t/src/expect-loaded"
    [ ${#notloaded[@]} -gt 0 ] && [ "$verdict" = PASS ] && verdict="FAIL(importable)"
  fi
  # A fixture may list, in `standalone`, files of the fixture to check cold on
  # their own, each in a fresh cache: a module's verdict must not depend on
  # whether it is the one named on the command line or a module of the cone.
  # The fixture's Main.agda then holds nothing but the imports, so its cold
  # exit is theirs, and each listed file must exit the same alone.  Cold,
  # write and warm all check the import the same way, so they agree with each
  # other on such a difference; only this comparison sees it.
  alonediff=()
  if [ "$kind" = fixture ] && [ -f "$t/src/standalone" ]; then
    while read -r f; do
      [ -z "$f" ] && continue
      s="$t/alone-${f//\//_}"; mkdir -p "$s.cache"
      run "$s.cache" "$s" "$cwd" --ignore-interfaces -i . -i "$prim" "$f"
      cmp -s "$s.exit" "$t/cold.exit" || alonediff+=("$f:exit=$(cat "$s.exit")")
    done < "$t/src/standalone"
    [ ${#alonediff[@]} -gt 0 ] && [ "$verdict" = PASS ] && verdict="FAIL(standalone)"
  fi
  # A fixture with an `agda-parity` file is also run by the reference agda
  # 2.9.0 (fresh copy, its own _build, 10G cap), and the cold run must agree
  # with it: exit 0 or not, and the `error: [Tag]` of a rejection.  Cold ==
  # warm is checked above, so the warm run agrees with agda too.  Without
  # this, a loss common to every run of ours (or one where cold and warm are
  # wrong the same way) passes.
  agdanote=""
  if [ "$kind" = fixture ] && [ -f "$t/src/agda-parity" ]; then
    cp -r "$here/iface-import-parity/cases/$what" "$t/agda"
    ( cd "$t/agda" && systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=10G \
        agda --no-default-libraries -i . Main.agda >"$t/agda.out" 2>&1 ); ae=$?
    atag=$(grep -oE 'error: \[[A-Za-z0-9_.]+\]' "$t/agda.out" | head -1)
    rtag=$(cat "$t/cold.out" "$t/cold.err" | grep -oE 'error: \[[A-Za-z0-9_.]+\]' | head -1)
    re=$(cat "$t/cold.exit")
    if [ "$ae" -ne 0 ] && [ "$re" -eq 0 ]; then verdict="WRONG-ACCEPT"
    elif [ "$ae" -ne 0 ] && [ "$(cat "$t/warm.exit")" -eq 0 ]; then verdict="WRONG-ACCEPT(warm)"
    elif [ "$ae" -eq 0 ] && [ "$re" -ne 0 ]; then
      [ "$verdict" = PASS ] && verdict="FAIL(agda:over-reject)"
    elif [ "$atag" != "$rtag" ] && [ "$re" -ne 86 ]; then
      [ "$verdict" = PASS ] && verdict="FAIL(agda:reason)"
    fi
    agdanote=" agda=$ae${atag:+ ${atag#error: }}"
  fi
  printf '%-10s %-55s exit=%s wrote=%s loaded=%s%s\n' "$verdict" "$c" "$(cat "$t/cold.exit")" "$wrote" "$loaded" "$agdanote"
  if [ "$verdict" != PASS ]; then
    bad=1
    for r in write warm; do
      if ! same "$t/cold" "$t/$r"; then
        echo "  --- cold vs $r: exit $(cat "$t/cold.exit") vs $(cat "$t/$r.exit")"
        diff "$t/cold.out" "$t/$r.out" | head -8 | sed 's/^/  out /'
        diff "$t/cold.err.f" "$t/$r.err.f" | head -8 | sed 's/^/  err /'
      fi
    done
    [ ${#notloaded[@]} -gt 0 ] && echo "  --- not loaded from an interface in the warm run: ${notloaded[*]}"
    [ ${#alonediff[@]} -gt 0 ] && echo "  --- checked alone, a different exit from Main's cold $(cat "$t/cold.exit"): ${alonediff[*]}"
  fi
done
echo "$n case(s)"
exit $bad

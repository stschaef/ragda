#!/usr/bin/env bash
# Parallel checking (-j, crate::chase) and --build-library
# (Interaction/BuildLibrary.hs) against agda 2.9.0.
#
# Each row is a small library under par-oracle/cases/<Row>/, and `cmd` says
# what to run in its root: `file <path>` (a batch run of one file) or
# `build-library`.  Every row is run by agda -j4 and by ragda without -j and
# with -j4, each in a fresh copy with a fresh interface cache:
#
#   * Acc* must exit 0 and Rej* non-zero, under agda and both ragda runs;
#     AGDA-MISMATCH is reported first, and a ragda run that accepts a Rej row
#     is WRONG-ACCEPT (or WRONG-ACCEPT(-j4));
#   * the two ragda runs must give the same exit code (J-DIFF), the same
#     stdout modulo what upstream's -j itself leaves free (the `(k/n) `
#     prefixes, the import-stack indentation and the order of lines: SAME-OUT),
#     and, for build-library rows, byte-identical interface files (IFACE-DIFF).
#
# RejLateLib: the only error is in Z, which nothing imports and which sorts
# last; at -j4 every other module is checked first by workers, and the run
# must still end in Z's error.  RejMetaLib/File: an unsolved meta in an import
# is an error of that module (`tcWarningsToError`).  RejNoLibrary: no
# .agda-lib, "No library found to build".  AccDotIncludeLib: `include: .`;
# the `Checking` lines name each file with no `.` component, at -j1 as at
# -j4.  AccHeaderlessFile: two headerless modules; each mints its names under
# its file's root name, so the import's image (written by its own run under
# -j4) does not collide with the main module's names (before the fix `B = A`
# read as `B = B`: J-DIFF, termination error at -j4 only).
#
# Options at the root of --build-library (`getInterface`'s
# `addOptionsCompatibilityWarnings` against the library's options, and
# `postCheckModule`, BuildLibrary.hs:107, which drops InfectiveImport only):
# RejLibFlagWithKLib, a `--with-K` file under `flags: --without-K`, is
# `[CoInfectiveImport]` for agda at -j1 (cmd `build-library seq`: agda is run
# without -j, because agda -j4's chaseModule never asks and accepts it);
# RejSafeWithKLib, a `--safe` file importing a `--with-K` one, is rejected at
# that import; AccMixedOptionsLib mixes `--with-K`, `--safe --without-K` and
# `--guardedness` files, which the library's own options do not have.
# Must-fail for those: asking the root edge no row at all
# (`chase::library_edge` returning None) turns RejLibFlagWithKLib into
# WRONG-ACCEPT; asking it the infective rows too (`options_compatible(..,
# true)` there) turns AccMixedOptionsLib into OVER-REJECT.
#
# Must-fail: treating a failed module of --build-library as built
# (chase::settle returning Built::Ok for every outcome) turns RejDeepLib,
# RejEqLib, RejLateLib and RejMetaLib into WRONG-ACCEPT.
#
# Exit 0 iff every row passes.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
ragda="${RAGDA:-$root/target/release/ragda}"
cases="$here/par-oracle/cases"
# Not under /tmp: --build-library looks for an .agda-lib up the directory
# tree, and a stray one there would change the answer.
mkdir -p "$root/target"
work="$(mktemp -d "$root/target/par-oracle.XXXXXX")"
trap 'rm -rf "$work"' EXIT
KNOWN_OVER_REJECT=" "
bad=0
# What upstream's -j leaves free: the `(k/n) ` prefixes, the indentation, the
# order of lines, and a `Checking` line for a module that is never reached
# because an import failed first (its `chaseModule` re-throws the error).  So
# everything else must be equal, and -jN's `Checking` lines a subset of -j1's.
chk() { sed -E 's/^\( *[0-9]+\/[0-9]+\) //; s/^ +//' "$1" | grep -E '^(Checking|Finished|Loading) ' | sort; }
rest() { sed -E 's/^\( *[0-9]+\/[0-9]+\) //; s/^ +//' "$1" | grep -vE '^(Checking|Finished|Loading) ' | sort; }
same_out() { cmp -s <(rest "$1") <(rest "$2") && [ -z "$(comm -13 <(chk "$1") <(chk "$2"))" ]; }
for d in "$cases"/*/; do
  n="$(basename "$d")"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  read -r what file <"$d/cmd"
  args=(); [ "$what" = file ] && args=("$file") || args=(--build-library)
  aj=(-j4); [ "$what" = build-library ] && [ "$file" = seq ] && aj=()
  for who in agda r1 r4; do
    # One place for every run: the paths are in the output and in the
    # interface file names.
    rm -rf "$work/lib"; cp -r "$d" "$work/lib"; mkdir -p "$work/$who.cache"
    if [ $who = agda ]; then
      ( cd "$work/lib" && systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=10G \
          agda "${aj[@]}" "${args[@]}" >"$work/$who.out" 2>&1 ); echo $? >"$work/$who.exit"
    else
      j=(); [ $who = r4 ] && j=(-j4)
      ( cd "$work/lib" && RAGDA_IFACE_DIR="$work/$who.cache" systemd-run --user --scope -q \
          --slice=ragda.slice -p MemoryMax=4G "$ragda" "${j[@]}" "${args[@]}" \
          >"$work/$who.out" 2>"$work/$who.err" ); echo $? >"$work/$who.exit"
    fi
  done
  a=$(cat "$work/agda.exit"); r1=$(cat "$work/r1.exit"); r4=$(cat "$work/r4.exit")
  v() { [ "$1" -eq 0 ] && echo ok || echo no; }
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && known=1
  if [ "$(v $a)" != "$want" ]; then verdict=AGDA-MISMATCH
  elif [ "$want" = no ] && [ "$r1" -eq 0 ]; then verdict=WRONG-ACCEPT
  elif [ "$want" = no ] && [ "$r4" -eq 0 ]; then verdict="WRONG-ACCEPT(-j4)"
  elif [ "$r1" != "$r4" ]; then verdict=J-DIFF
  elif [ "$(v $r1)" != "$want" ] && [ $known -eq 1 ] && [ "$r1" -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  elif [ "$(v $r1)" != "$want" ]; then verdict=OVER-REJECT
  elif ! same_out "$work/r1.out" "$work/r4.out"; then verdict=SAME-OUT
  elif [ "$what" = build-library ] && ! diff -r "$work/r1.cache" "$work/r4.cache" >/dev/null; then verdict=IFACE-DIFF
  else verdict=PASS
  fi
  case "$verdict" in PASS|KNOWN-OVER-REJECT) ;; *) bad=1 ;; esac
  printf '%-14s want=%-2s agda=%-3s ragda=%-3s ragda-j4=%-3s %s\n' "$n" "$want" "$a" "$r1" "$r4" "$verdict"
  if [ "$verdict" = SAME-OUT ]; then diff <(rest "$work/r1.out") <(rest "$work/r4.out") | head -6 | sed 's/^/    /'; fi
done
exit $bad

#!/usr/bin/env bash
# One row of the option matrix (scripts/option-matrix-oracle.sh,
# scripts/option-matrix-full.sh).  Not meant to be run by hand.
#
#   run-one.sh <cases-dir> <agda> <ragda> '<case>|<cli>|<main>|<helper>'
#
# <case> names <cases-dir>/<case>.agda.  <cli> is given on both command
# lines; <main>, if not empty, is put in an OPTIONS pragma at the top of the
# case; <helper>, if not empty (or "-" for an empty pragma), makes a module
# OptHelper with that OPTIONS pragma, imported by the case right after its
# `module ... where` line.  Options within a field are separated by spaces.
#
# Prints one tab-separated line:
#   case cli main helper agda-exit agda-error ragda-exit ragda-error class
# where an error is the first `error: [Name]` of the output ("-" on exit 0,
# "?" if there is none), and class is
#   MATCH         both exit 0, or both reject with the same error name;
#   WRONG-ACCEPT  ragda exits 0, agda does not;
#   OVER-REJECT   agda exits 0, ragda does not; or agda 42 and ragda 86;
#   DIFF-ERROR    both reject (ragda not 86), with different error names.
set -uo pipefail
cases="$1"; agda="$2"; ragda="$3"; spec="$4"
IFS='|' read -r case cli main helper <<<"$spec"
work="$(mktemp -d)"; trap 'rm -rf "$work"' EXIT
src="$cases/$case.agda"
{
  [[ -n "$main" ]] && printf '{-# OPTIONS %s #-}\n' "$main"
  if [[ -n "$helper" ]]; then
    awk '{ print } !done && /^module .* where/ { print "import OptHelper"; done = 1 }' "$src"
  else
    cat "$src"
  fi
} > "$work/$case.agda"
if [[ -n "$helper" ]]; then
  h="$helper"; [[ "$h" == - ]] && h=""
  printf '{-# OPTIONS %s #-}\nmodule OptHelper where\n' "$h" > "$work/OptHelper.agda"
fi
errname() {
  local n
  n="$(grep -o -m1 -E 'error: \[[A-Za-z0-9_.]+\]' "$1" | head -1 | sed -E 's/.*\[(.*)\]/\1/')"
  echo "${n:-?}"
}
read -r -a cliv <<<"$cli"
( cd "$work" && timeout 30 "$agda" --no-libraries "${cliv[@]}" "$case.agda" ) >"$work/a.out" 2>&1; ra=$?
rm -rf "$work/_build"
( cd "$work" && RAGDA_IFACE_DIR="$work/ri" timeout 30 "$ragda" --no-libraries "${cliv[@]}" "$case.agda" ) >"$work/r.out" 2>&1; rr=$?
ea=-; er=-
[[ $ra -ne 0 ]] && ea="$(errname "$work/a.out")"
[[ $rr -ne 0 ]] && er="$(errname "$work/r.out")"
if [[ $ra -eq 0 && $rr -eq 0 ]]; then cls=MATCH
elif [[ $rr -eq 0 ]]; then cls=WRONG-ACCEPT
elif [[ $ra -eq 0 ]]; then cls=OVER-REJECT
elif [[ $rr -eq 86 && $ra -ne 86 ]]; then cls=OVER-REJECT
elif [[ "$ea" == "$er" ]]; then cls=MATCH
else cls=DIFF-ERROR
fi
printf '%s\t%s\t%s\t%s\t%d\t%s\t%d\t%s\t%s\n' "$case" "${cli:--}" "${main:--}" "${helper:--}" "$ra" "$ea" "$rr" "$er" "$cls"

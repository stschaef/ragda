#!/usr/bin/env bash
# A record expression at a type that is not yet known: `guessRecordType`
# (Rules/Term.hs:1180) with `findPossibleRecords` (Records.hs:228), from
# both `checkRecordExpression` and `checkRecordWhere`; and the alias
# checker's `checkDontExpandLast` (Rules/Term.hs:1924), which the guessed
# path made reachable.
#
#   scripts/guess-record-oracle.sh
#
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both,
# and AGDA-MISMATCH is reported first.  A row whose first line is
# `-- ragda-error: Tag` must also make ragda print `[Tag]`.
#
# The guess is checked, not trusted: `coerce cmp v inferred t` compares the
# guessed record type with the expected one.  A wrong accept would be a
# record value admitted at a type it does not inhabit (RejGuessThenOther).
#
# Must-fail evidence (env-gated mutants, built, run and reverted):
#   no `coerce` after the guess (return the value at the guessed type)
#        -> RejGuessThenOther WRONG-ACCEPT (a record accepted as a Bool);
#           the Acc rows OVER-REJECT (their metas stay unsolved);
#   findPossibleRecords without the isNameInScope filter
#        -> RejGuessOutOfScope WRONG-ACCEPT (a private record guessed);
#   several candidates committed to the first instead of postponing
#        -> AccGuessAmbiguousResolved OVER-REJECT;
#   checkAlias clearing ExpandLast for every alias (the state before this
#   port)
#        -> AccAliasInstanceField OVER-REJECT.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/guess-record-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$cases"/*.agda "$work"/
bad=0
run_agda() {
  systemd-run --user --scope --slice=ragda.slice -q -p CPUWeight=50 -p MemoryMax=10G -- timeout 120 agda "$@"
}
run_ragda() {
  systemd-run --user --scope --slice=ragda.slice -q -p CPUWeight=50 -p MemoryMax=4G -- timeout 60 "$ragda" "$@"
}
for f in "$work"/Acc*.agda "$work"/Rej*.agda "$work"/Fail*.agda; do
  [ -e "$f" ] || continue
  n="$(basename "$f" .agda)"
  stale=0
  case "$n" in Acc*) want=ok ;; Fail*) want=no; stale=1 ;; *) want=no ;; esac
  rm -rf "$work/_build"
  run_agda --ignore-interfaces --no-write-interfaces --no-default-libraries -i "$work" "$f" >/dev/null 2>&1; a=$?
  out="$(run_ragda --ignore-interfaces --no-write-interfaces -i "$work" -i "$prim" "$f" 2>&1)"; r=$?
  av=$([ "$a" = 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  tag="$(sed -n '1s/^-- ragda-error: *//p' "$f")"
  if [ $stale -eq 1 ]; then
    if [ "$rv" = ok ]; then verdict=WRONG-ACCEPT; bad=1; else verdict=PASS-AGDA-STALE; fi
  elif [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  if [ "$rv" = no ] && [ -n "$tag" ] && ! grep -qF "[$tag]" <<<"$out"; then
    verdict="$verdict WRONG-TAG(want $tag)"; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad
